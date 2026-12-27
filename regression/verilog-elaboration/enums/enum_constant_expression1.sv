module main(input clk, input [7:0] data);

  typedef enum { ZERO, ONE, TWO, THREE } enum_t;

  // Enum names are allowed where a constant expression is required.
  wire [THREE:ZERO] part_select = data[THREE:ZERO];
  wire [1:0] indexed_part_select = data[ONE +: TWO];
  wire [2:0] replication = {THREE{data[0]}};

  p0: assert property ($bits(part_select) == 4);
  p1: assert property (part_select == data % 16);
  p2: assert property (indexed_part_select == (data >> 1) % 4);
  p3: assert property (replication == (data % 2 == 1 ? 7 : 0));

endmodule
