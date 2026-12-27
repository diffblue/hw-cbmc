// non-ANSI ports without a net type and a data type are wire nets
// (23.2.2.3): two drivers of an output port are resolved (Table 6-2), an
// undriven one is z; `output r; reg r;` is a variable (23.2.2.1)
module sub(p, q, u, r);
  input p;
  output q, u;
  output r;
  reg r;
  assign q = p;
  assign q = 1'b0;
  always @(p) r = p;
endmodule
module top;
  reg p;
  wire q, u, r;
  sub s(p, q, u, r);
  initial begin
    p = 0; #1 $display("%b %b %b %b", p, q, u, r);
    p = 1; #1 $display("%b %b %b %b", p, q, u, r);
  end
endmodule
