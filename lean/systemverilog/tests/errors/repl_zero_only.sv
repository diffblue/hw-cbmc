// the zero replication appears alone within a concatenation (11.4.12.1)
module top (input logic [31:0] a, output logic [31:0] c);
  localparam int P = 32;
  assign c = { {{32-P{1'b1}}}, a[P-1:0] };
endmodule
