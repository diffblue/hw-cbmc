// The array query functions (20.7) at run time: scalars, enums, the
// dimension argument and dynamically sized dimensions
module top;
  typedef enum logic [0:2] { A, B } e_t;
  logic s;
  e_t e;
  int i;
  logic [5:2][1:3] m [7:0][2:-1];
  int q [$];
  string str;
  int d;
  initial begin
    $display("%0d %0d %0d", $dimensions(s), $unpacked_dimensions(s), $left(s));
    $display("%0d %0d %0d", $dimensions(e), $left(e), $right(e));
    $display("%0d %0d", $dimensions(i), $left(i));
    $display("%0d %0d", $dimensions(m), $unpacked_dimensions(m));
    for (d = 0; d <= 5; d++)
      $display("%0d: %0d %0d %0d %0d %0d %0d", d, $left(m, d), $right(m, d),
               $low(m, d), $high(m, d), $size(m, d), $increment(m, d));
    $display("%0d %0d %0d", $dimensions(q), $size(q), $right(q));
    q = '{1, 2, 3};
    $display("%0d %0d %0d", $unpacked_dimensions(q), $size(q), $right(q));
    str = "abcd";
    $display("%0d %0d %0d", $dimensions(str), $unpacked_dimensions(str),
             $size(str));
  end
endmodule
