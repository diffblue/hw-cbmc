// A slice of a queue (IEEE 1800-2017 7.10.1) as the target of an
// assignment is reported, not ignored.

module top;
  int q[$] = '{1, 2, 3, 4};

  initial begin
    $display("%p", q[1:2]);
    q[1:2] = '{5, 6};
    $display("not reached");
  end
endmodule
