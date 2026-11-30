import sympy as s,json,time,math
st=time.monotonic(); L=[2,1]
for i in range(2,81):L.append(L[-1]+L[-2])
seen={}; collisions=[]; total=0
for j in range(2,len(L)):
 for i in range(j):
  delta=L[j]-L[i]
  for a in s.divisors(delta):
   if a*a>delta:break
   b=delta//a
   if (a+b)%2:continue
   u=(a+b)//2;v=(b-a)//2;n=L[i]+u*u
   pairs=seen.setdefault(n,set());pairs.update([(i,u),(j,v)])
   if len(pairs)>3:
    result={'witness':n,'pairs':sorted(pairs),'seconds':time.monotonic()-st}
    print(json.dumps(result),flush=True);json.dump(result,open('/tmp/finite-lucas-scan.json','w'));raise SystemExit
  total+=1
 if j%10==0:print(j,total,len(seen),time.monotonic()-st,flush=True)
result={'witness':None,'lucas_index_max':80,'pairs_factored':total,'collisions':len(seen),'seconds':time.monotonic()-st}
json.dump(result,open('/tmp/finite-lucas-scan.json','w'));print(json.dumps(result))
