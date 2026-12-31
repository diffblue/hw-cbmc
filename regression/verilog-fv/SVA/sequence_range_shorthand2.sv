module main(input clk);

  reg [2:0] x = 0;

  // 0, 1, 2, 3, 3, ...
  always @(posedge clk)
    if(x < 3) x <= x + 1;

  // The shorthands are kept when the arguments are substituted.
  sequence s(y);
    y[+] ##[*] x==3;
  endsequence

  sequence t(y);
    y[*1:$] ##[0:$] x==3;
  endsequence

  initial p0: assert property (s(x==0));
  initial p1: assert property (t(x==0));

endmodule
