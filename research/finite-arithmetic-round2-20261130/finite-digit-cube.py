import json,time
st=time.monotonic();cache={1:0};best=(0,1);tested=0;stops={"cycle":0,"step_cap":0,"bit_cap":0}

def nxt(n):
 p=1
 for c in str(n):
  if c!='0':p*=int(c)
 return p**3

def run(n):
 path=[];seen=set()
 while n not in cache and n not in seen and len(path)<30 and n.bit_length()<2000:
  path.append(n);seen.add(n);n=nxt(n)
 if n in cache:
  v=cache[n]
  for t in reversed(path):v+=1;cache[t]=v
  return cache[path[0]] if path else cache[n]
 if n in seen:stops["cycle"]+=1
 elif len(path)>=30:stops["step_cap"]+=1
 else:stops["bit_cap"]+=1
 return None
lim=10**18
for a in range(60):
 for b in range(39):
  for c in range(27):
   t=2**a*3**b*5**c
   if t>lim:break
   d=0
   while t*7**d<=lim:
    k=t*7**d;v=run(k**3);tested+=1
    if v is not None and v>best[0]:
     best=(v,k**3);print('best',best,'tested',tested,flush=True)
    if v is not None and 10<v<=30:
     json.dump({'witness':k**3,'steps':v},open('/tmp/finite-digit-cube.json','w'));raise SystemExit
    d+=1
r={'witness':None,'product_limit':lim,'tested':tested,'max_steps':best,'seconds':time.monotonic()-st,'stops':stops,'iteration_cap':30,'intermediate_bit_cap':2000}
json.dump(r,open('/tmp/finite-digit-cube.json','w'));print(r)
