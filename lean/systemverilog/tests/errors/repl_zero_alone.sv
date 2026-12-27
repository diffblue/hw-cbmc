// a replication with a zero multiplier outside a concatenation (11.4.12.1)
module top (input logic [31:0] a);
  localparam int P = 32;
  initial $displayb({32-P{1'b1}}, a[P-1:0]);
endmodule
