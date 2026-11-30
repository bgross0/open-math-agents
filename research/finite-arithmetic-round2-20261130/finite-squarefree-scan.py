import numpy as np,time,json
start=time.monotonic();N=1000000;s=np.ones(N+1,dtype=bool);s[:2]=False
for k in range(2,int(N**.5)+1):
 if s[k]:s[k*k::k]=False
q=np.flatnonzero(s).astype(np.uint64);mod=q*q;v=np.ones(len(q),dtype=np.uint64);a=np.zeros(len(q),dtype=np.uint64);out=[]
for n,p in enumerate(q[q<=100000],1):
 a=(a*p+v)%mod;v=(v*p)%mod
 for tag,test in [('primorial_minus',v==1),('primorial_plus',v==mod-1),('reciprocal_sum',a==0)]:
  ii=np.flatnonzero((q>p)&test)
  if len(ii):
   for j in ii:out.append({'tag':tag,'n':n,'p':int(p),'q':int(q[j])});print(out[-1],flush=True)
 if out:break
print('elapsed',time.monotonic()-start,'hits',out);json.dump({'p_bound':100000,'q_bound':N,'hits':out,'seconds':time.monotonic()-start},open('/tmp/finite-squarefree-scan.json','w'),indent=2)
