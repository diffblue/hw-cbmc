module main(input clk, input a);

  // $past with zero ticks is the value of its argument now.
  // The argument contains a further $past.
  p1: assert property (@(posedge clk) $past($past(a), 0) == $past(a));

endmodule
