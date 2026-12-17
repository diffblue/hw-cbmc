// the multiplier of a replication is a non-negative constant (11.4.12.1)
module top (output logic [3:0] y);
  localparam int W = 5;
  assign y = {{4-W{1'b0}}, 4'b1};
endmodule
