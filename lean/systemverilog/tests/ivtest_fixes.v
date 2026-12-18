// Constructs found with the Icarus Verilog test suite.
`timescale 1ns/10ps
`default_nettype wire
module child(o);
  output o;
  wire tmp = 1'b1;
  assign o = tmp;
endmodule
module top;
  parameter LEN = 8;
  // a function whose signature uses a parameter declared later (13.4)
  reg [7:0] r;
  initial r = f(3);
  // a hierarchical reference to an instance declared later (23.6)
  wire w = c.tmp;
  initial #1 $display("%b", c.tmp);
  child c(o);
  // old-style ports redeclared with a type in the body (13.3)
  function integer g;
    input x;
    real x;
    g = x * 2;
  endfunction
  function [LEN-1:0] f(input [LEN-1:0] v);
    f = v + g(1.5);
  endfunction
  // a non-ANSI output without a type is a net: two drivers (23.2.2.3)
  sub s(n, 1'b1);
  wire n;
  // a parameter whose constant function uses `disable`, which the
  // evaluator of constant functions does not support: not an error
  function [31:0] pow2(input [5:0] x);
    begin : body
      pow2 = 1;
      while (1) begin
        if (x == 0) disable body;
        pow2 = 2 * pow2;
        x = x - 1;
      end
    end
  endfunction
  localparam P2 = pow2(8);
  // $sdf_annotate (32.3)
  initial if (0) $sdf_annotate("x.sdf", c);
endmodule
module sub(out, a);
  output out;
  input a;
  buf (out, a);
  buf (out, a);
endmodule
