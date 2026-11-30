import time,json
st=time.monotonic();count=0
for x in range(2,301):
 for y in range(x+1,1001):
  n=x**y-y**x
  if n<=0:continue
  d=len(str(n))
  if d>11 and n>10**d-d**10:
   print(json.dumps({'witness':[d,x,y],'value':str(n),'seconds':time.monotonic()-st}));raise SystemExit
  count+=1
print(json.dumps({'witness':None,'x_max':300,'y_max':1000,'cases':count,'seconds':time.monotonic()-st}))
