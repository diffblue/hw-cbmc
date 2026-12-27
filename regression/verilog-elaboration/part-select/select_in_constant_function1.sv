module main(input clk);

  // Selects of the local variables and of the argument of a constant
  // function.  The index is an index into the declared range (1800-2017
  // 7.4.5, 11.5.1).
  function automatic logic [3:0] select(logic [0:7] argument, integer k);
    logic [11:4] descending;
    logic [3:-4] negative;
    descending = 8'b10100110;
    negative = 8'b10100110;
    select = {
      argument[k], descending[k + 4], negative[k - 4], descending[5]};
  endfunction

  localparam P0 = select(8'b10100110, 0);
  localparam P1 = select(8'b10100110, 1);
  localparam P2 = select(8'b10100110, 2);
  localparam P3 = select(8'b10100110, 3);

  p0: assert property (@(posedge clk) P0 == 4'b1001);
  p1: assert property (@(posedge clk) P1 == 4'b0111);
  p2: assert property (@(posedge clk) P2 == 4'b1111);
  p3: assert property (@(posedge clk) P3 == 4'b0001);
  p4: assert property (@(posedge clk) P0 == 4'b0001);

endmodule
