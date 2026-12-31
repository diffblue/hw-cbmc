// The number of elements of the source and of the slice shall be equal;
// for a dynamic array, this is a run-time error (IEEE 1800-2017 7.6).

module top;
  int a[7:0], d[];

  initial begin
    d = new[2];
    a[3:2] = d;
    $display("ok");
    a[3:1] = d;
    $display("not reached");
  end
endmodule
