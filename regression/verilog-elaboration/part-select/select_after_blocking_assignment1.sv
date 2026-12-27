module main(input clk, input [7:0] b, input [1:0] i);

  // Bit-selects with a variable index of a vector that was assigned
  // earlier in the same block.  The index is an index into the declared
  // range of the vector (1800-2017 7.4.5, 11.5.1).
  logic [11:4] descending;
  logic [0:7] ascending;
  logic [-1:-8] negative;
  bit [11:4] two_valued;
  logic [7:0] zero_based;
  logic r_descending, r_ascending, r_negative, r_two_valued, r_zero_based;

  always_comb begin
    descending = b;
    r_descending = descending[i + 4];
  end

  always_comb begin
    ascending = b;
    r_ascending = ascending[i];
  end

  always_comb begin
    negative = b;
    r_negative = negative[$signed({1'b0, i}) - 8];
  end

  always_comb begin
    two_valued = b;
    r_two_valued = two_valued[i + 4];
  end

  always_comb begin
    zero_based = b;
    r_zero_based = zero_based[i];
  end

  p0: assert property (@(posedge clk) r_descending == b[i]);
  p1: assert property (@(posedge clk) r_ascending == b[7 - i]);
  p2: assert property (@(posedge clk) r_negative == b[i]);
  p3: assert property (@(posedge clk) r_two_valued == b[i]);
  p4: assert property (@(posedge clk) r_zero_based == b[i]);
  p5: assert property (@(posedge clk) r_descending == b[i + 4]);

endmodule
