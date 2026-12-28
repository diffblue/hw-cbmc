module main(input clk);

  // count up
  int x = 0;

  always_ff @(posedge clk)
    x++;

  // 1800-2017 16.15: the default applies in the scope of the declaration and
  // its subscopes, which include generate blocks.
  default disable iff (x == 3);

  p0: assert property (@(posedge clk) x != 3);

  if(1) begin : g
    // passes, owing to the default
    p1: assert property (@(posedge clk) x != 3);

    // fails, since x == 4 is not disabled
    p2: assert property (@(posedge clk) x != 4);

    // fails, since disable iff in the statement overrides the default
    p3: assert property (@(posedge clk) disable iff (0) x != 3);

    // never passes, owing to the default
    p4: cover property (@(posedge clk) x == 3);

    // a procedural concurrent assertion (16.14.6); passes
    always @(posedge clk)
      p5: assert property (x != 3);
  end

  for(genvar i = 0; i < 2; i++) begin : l
    // nested generate block; passes
    if(1) begin : n
      p6: assert property (@(posedge clk) x != 3);
    end
  end

  if(1) begin : own
    // This overrides the default of the module.
    default disable iff (x == 4);

    p7: assert property (@(posedge clk) x != 3); // fails
    p8: assert property (@(posedge clk) x != 4); // passes
  end

endmodule
