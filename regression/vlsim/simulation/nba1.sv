// A nonblocking assignment evaluates its right-hand side right away, and
// updates the variable in the NBA region of the time slot (1800-2017
// 10.4.2), i.e., after the Active and Inactive regions.  The updates are
// done in the order of the assignments.
module top;
  integer a = 1, b = 2, c = 0;
  initial begin
    a <= b;
    b <= a;
    c <= 3;
    c <= 4;
    $display("1: a=%0d b=%0d c=%0d", a, b, c);
    #0 $display("2: a=%0d b=%0d c=%0d", a, b, c);
    #1 $display("3: a=%0d b=%0d c=%0d", a, b, c);
  end
endmodule
