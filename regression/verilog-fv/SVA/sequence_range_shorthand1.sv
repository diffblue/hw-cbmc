module main(input clk);

  reg [2:0] x = 0;

  // 0, 1, 2, 3, 3, ...
  always @(posedge clk)
    if(x < 3) x <= x + 1;

  // The shorthands are printed as written.
  initial p0: assert property (x==0 ##[*] x==3);
  initial p1: assert property (x==0 ##[+] x==3);
  initial p2: assert property (x==0[*] ##1 x==1);
  initial p3: assert property (x==0[+] ##1 x==1);

  // So are the ranges that they abbreviate, 1800-2017 16.7 and 16.9.2.
  initial q0: assert property (x==0 ##[0:$] x==3);
  initial q1: assert property (x==0 ##[1:$] x==3);
  initial q2: assert property (x==0[*0:$] ##1 x==1);
  initial q3: assert property (x==0[*1:$] ##1 x==1);

  // nested
  initial r0: assert property (x==0 ##1 x==1 ##[*] x==3);
  initial r1: assert property (x==0 ##[+] x==1 ##1 x==2);
  initial r2: assert property (x==0 ##[+] x==1 ##[*] x==3);
  initial r3: assert property (x==0 ##1 x==1 ##[0:$] x==3);

endmodule
