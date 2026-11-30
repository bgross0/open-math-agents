#include <cstdint>
#include <cstdio>
#include <chrono>
#include <cstdlib>
unsigned limit=12;
uint64_t tested=0; bool found=false;
void dfs(uint64_t n,uint64_t prod,unsigned sum,unsigned depth){
 if(depth){++tested;if(n%(prod*sum)==0){printf("{\"witness\":%llu,\"product\":%llu,\"sum\":%u}\n",(unsigned long long)n,(unsigned long long)prod,sum);found=true;return;}}
 if(depth==limit||found)return;
 const unsigned digits[]={3,5,7,9};
 for(unsigned d: digits){dfs(10*n+d,prod*d,sum+d,depth+1);if(found)return;}
}
int main(int argc,char**argv){if(argc>1)limit=std::strtoul(argv[1],nullptr,10);if(limit>15)return 2;auto st=std::chrono::steady_clock::now();dfs(0,1,0,0);if(!found)printf("{\"witness\":null,\"max_digits\":%u,\"tested\":%llu,\"seconds\":%.6f}\n",limit,(unsigned long long)tested,std::chrono::duration<double>(std::chrono::steady_clock::now()-st).count());}
