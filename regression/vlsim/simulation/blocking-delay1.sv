// A blocking assignment with an intra-assignment delay evaluates its
// right-hand side, suspends the process, and assigns when the process is
// resumed (1800-2017 9.4.5).  The left-hand side is evaluated after the
// delay.  A zero delay resumes the process in the Inactive region.
module top;
  integer a = 0, b = 1, c = 0, i = 0;
  reg [3:0] v = 0;
  initial begin
    c = #0 3;
    $display("c=%0d", c);
    a = #5 b;
    $display("a=%0d", a);
    v[i] = #2 1;
    $display("v=%b", v);
  end
  initial begin
    $display("c=%0d", c);
    #1 b = 2;
    #1 $display("a=%0d", a);
    #4 i = 2; // time 6, between the statement and the assignment
  end
endmodule
