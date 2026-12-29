// Ports may use SystemVerilog datatypes.
module main(input logic [31:0] data);

  final1: assert property ($bits(data) == 32);

endmodule
