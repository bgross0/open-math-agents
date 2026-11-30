import json,time,sympy as s
st=time.monotonic();M=20000;ad=[0]*(M+1)
spf=list(range(M+1))
for p in range(2,M+1):
 if spf[p]==p:
  for j in range(p*p,M+1,p):
   if spf[j]==j:spf[j]=p
for k in range(2,M+1):
 p=spf[k];a=k//p;ad[k]=a+p*ad[a]
P=1;dP=0;ps=list(s.primerange(2,150));count=0
for i in range(1,19):
 p=ps[i-1];dP=P+p*dP;P*=p
 for k in range(1,M+1):
  n=P*k;d=k*dP+P*ad[k];r=k;v=1
  for q in ps[i:]:
   v*=q**(r%q);r//=q
   if v>d or not r:break
  if v==d and not r and n!=6:
   ans={'witness':n,'primorial_index':i,'multiplier':k,'derivative':d,'seconds':time.monotonic()-st}
   json.dump(ans,open('/tmp/finite-derivative-primorial.json','w'));print(ans);raise SystemExit
  count+=1
 print(i,P,count,time.monotonic()-st,flush=True)
ans={'witness':None,'max_primorial_index':18,'multiplier_max':M,'cases':count,'seconds':time.monotonic()-st}
json.dump(ans,open('/tmp/finite-derivative-primorial.json','w'));print(ans)
