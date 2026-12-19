// The JSON output (--json).
module json_m(input logic clk, input logic [1:0] d, output logic [1:0] q, output logic y);
  always_ff @(posedge clk) q <= d;
  assign y = &q;
endmodule
