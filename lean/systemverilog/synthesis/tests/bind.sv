// Bind directives (23.11): the bound instances are flattened like the
// instances of their target scopes.  `par` is bound into every instance
// of `counter` (a target scope), `eq` into `u1` only (a target
// instance); the parameter value and the actuals are those of the target
// scope.  The assertions of the bound modules are properties in the
// model-checking mode of the EBMC bridge only.
module par #(parameter int W = 1) (input logic [W-1:0] v, output logic odd);
  assign odd = ^v;
endmodule

module eq #(parameter logic [3:0] K = 0) (input logic clk, input logic [3:0] v);
  logic hit;
  always_ff @(posedge clk) hit <= v == K;
  a_hit: assert property (@(posedge clk) !hit);
endmodule

module counter #(parameter int W = 4) (input logic clk, output logic [W-1:0] q);
  wire odd;
  always_ff @(posedge clk) q <= q + 1'b1;
endmodule

module bind_m (input logic clk, output logic [3:0] a, output logic [1:0] b, output logic o);
  counter u1 (clk, a);
  counter #(.W(2)) u2 (clk, b);
  assign o = u1.odd ^ u2.odd;
  bind u1 eq #(.K(4'd9)) e (.clk(clk), .v(q));
endmodule

bind counter par #(.W(W)) p (.v(q), .odd(odd));
