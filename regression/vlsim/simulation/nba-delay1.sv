// A nonblocking assignment with an intra-assignment delay evaluates its
// right-hand side right away, and schedules the update in the NBA region
// of the time slot given by the delay (1800-2017 9.4.5, 10.4.2).  The
// process is not suspended.  A zero delay schedules the update in the NBA
// region of the current time slot.
module top;
  integer a = 0, b = 0, d = 7;
  initial begin
    a <= #5 d;
    d = 8;
    b <= #0 2;
    a <= #2 3;
    $display("0: a=%0d b=%0d", a, b);
    #1 $display("1: a=%0d b=%0d", a, b);
    #2 $display("3: a=%0d b=%0d", a, b);
    #2 $display("5: a=%0d b=%0d", a, b);
    #1 $display("6: a=%0d b=%0d", a, b);
  end
endmodule
