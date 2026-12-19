// The updates of the NBA region of a time slot are done before the events
// of the next time slot, which run in the Active region.
module top;
  integer x = 0;
  initial begin
    x <= 1;
    #1 x <= x + 1;
  end
  initial begin
    #1 $display("x=%0d", x);
    #0 $display("x=%0d", x);
    #1 $display("x=%0d", x);
  end
endmodule
