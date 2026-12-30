"""Adversarial tests, independent of checks.js. Python 3 + NumPy, no I/O beyond stdout."""
import numpy as np
import math,json
rng=np.random.default_rng(762041)
def charges(F,p,k):
    R=F[:k,k:].sum()
    a,b=np.triu_indices(len(p),1)
    i,j=F[a,b],F[b,a]
    E=((i-j)*np.log(np.divide(i,j,out=np.ones_like(i),where=j>0))).sum()/R
    H=np.sqrt(F[:k,k:]*F[k:,:k].T).sum()/R
    u=math.sqrt(max(0,1-H*H))
    Q=(F-np.diag(F.sum(1)))/p[:,None]
    total=4*u*math.atanh(u)
    valid=0
    for C,D in [(slice(k),slice(k,None)),(slice(k,None),slice(k))]:
        M=-Q[C,C]
        # Calculate via integrated survival using entry distribution, without fitting.
        ent=F[D,C].sum(0)/R
        h=np.linalg.solve(M,np.ones(len(ent)))
        t=ent@h
        v=2*(ent@np.linalg.solve(M,h))/t**2-1
        assert t*(ent@Q[C,D].sum(1))>=H**2-1e-8
        assert abs(t*R-p[C].sum())<1e-7
        if v>=1-1e-8: continue
        valid+=1
        y=(1-v)/(1+v)
        n=len(ent)-1
        assert n>0 and u*u>y
        z=2*u*y/(n*(u*u-y))
        assert 0<z<1
        total+=2*n*u*math.atanh(z)
    return (E-total)/max(1,E), valid
def attack():
    out={}
    for tag in ['ring','perturbed','multicycle','nearly_stalled','unequal_clocks']:
        best=1e6
        active=both=0
        for it in range(1000):
            k,l=rng.integers(2,10,size=2)
            N=k+l
            F=np.zeros((N,N))
            u=rng.uniform(.04,.984)
            p=[]
            for side,n,start in [(0,k-1,0),(1,l-1,k)]:
                z=rng.uniform(.05,.97)
                w=u/(2*z)
                y=u*u/(1+4*w/n)
                v=(1-y)/(1+y)
                p.extend([(v+(1-v)/n)/2]+[(1-v)/n]*(n-1)+[(v+(1-v)/n)/2])
                for j in range(start,start+n+1):
                    a=j;b=(j+1)%N
                    m=w if j<start+n else .5
                    F[a,b]=m+u/2
                    F[b,a]=m-u/2
            p=np.array(p)
            if tag=='unequal_clocks':
                p[:k]*=1e-4
                p[k:]*=1e3
            if tag in ('perturbed','multicycle','nearly_stalled'):
                eps=10**rng.uniform(-5,-1)
                p*=np.exp(eps*rng.normal(size=N))
                for _ in range(1 if tag=='perturbed' else 7):
                    ids=rng.choice(N,rng.integers(3,N+1),replace=False)
                    to=np.roll(ids,1)
                    a,b=rng.uniform(.1,1,2)*eps
                    F[ids,to]+=a
                    F[to,ids]+=b
                if tag=='nearly_stalled':
                    # Add a very fast, almost balanced hidden loop inside the larger label.
                    ids=np.arange(k) if k>=l else np.arange(k,N)
                    to=np.roll(ids,1)
                    F[ids,to]+=500
                    F[to,ids]+=500.001
            gap,hits=charges(F,p,k)
            assert gap>=-1e-7,(tag,it,gap)
            if tag in ('ring','unequal_clocks'): assert abs(gap)<1e-7
            if hits:
                active+=1;both+=int(hits==2);best=min(gap,best)
        out[tag]=dict(trials=1000,active=active,both=both,min_relative_slack=float(best))
    return out
if __name__=='__main__': print(json.dumps(attack(),indent=2))
