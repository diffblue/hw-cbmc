// A data type as the argument of $bits (20.6.2) and of the array query
// functions (20.7), in constant expressions and at run time
module top;
  typedef logic [3:0] n_t;
  localparam int B = $bits(logic [11:3]);
  localparam int H = $high(bit [7:2]);
  logic [$bits(bit signed [4:1]) - 1:0] v;
  initial begin
    $display("%0d %0d %0d", B, H, $bits(v));
    $display("%0d %0d", $bits(logic [11:3]), $bits(int unsigned));
    $display("%0d %0d %0d %0d", $left(logic [0:5]), $right(logic [0:5]),
             $low(bit [7:2]), $high(bit [7:2]));
    $display("%0d %0d %0d", $size(bit [7:2]), $increment(logic [0:3]),
             $increment(logic [3:0]));
    $display("%0d %0d %0d", $bits(type(logic [11:3])), $bits(n_t), $bits(int));
  end
endmodule
