// Nets of user-defined nettypes without a resolution function behave like
// variables of their data type with a single driver (6.6.7, 6.7.3)
package NetsPkg;
  nettype real realNet;
endpackage

typedef struct {
  real r;
  bit [3:0] b;
} T;

nettype T wT;
nettype logic [3:0] wL;

module drv(output NetsPkg::realNet o);
  real v = 0.25;
  assign o = v * 2;
  initial #5 v = 1.5;
endmodule

module top;
  import NetsPkg::*;
  realNet rn;
  wT tn;
  wL ln, lu;
  realNet sum = rn + 1.0;
  T tv;
  logic [3:0] lv = 4'h9;
  drv d(rn);
  assign tn = tv;
  assign ln = lv;
  initial begin
    tv.r = 2.5;
    tv.b = 4'h7;
    #1 $display("%0.2f %0.2f %0.2f %h %h %b", rn, sum, tn.r, tn.b, ln, lu);
    #10 $display("%0.2f %0.2f", rn, sum);
    lv = 4'h3;
    #1 $display("%h", ln);
  end
endmodule
