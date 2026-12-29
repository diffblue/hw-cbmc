module main;

  parameter P = 1;

  reg [7:0] out;

  generate
    case (P)
      0: assign out = 8'h00;
      1: assign out = 8'hff;
      default: assign out = 8'h42;
    endcase
  endgenerate

  p1: assert property (out == 8'hff);

endmodule
