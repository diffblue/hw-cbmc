// the multiplier of a replication has no x or z bits (11.4.12.1)
module top (output logic [3:0] y);
  assign y = {4'b1, {1'bz{1'b0}}};
endmodule
