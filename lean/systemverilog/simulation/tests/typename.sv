// $typename has no space before the ranges (20.6.1)
module top;
  logic [7:0] v;
  logic signed [7:0] v_signed;
  logic [1:0][3:0] packed_array;
  bit [7:0] unpacked_array [0:3];
  int queue [$];
  int associative_array [string];
  initial begin
    $display("%s", $typename(v));
    $display("%s", $typename(v_signed));
    $display("%s", $typename(v[3:0]));
    $display("%s", $typename(packed_array));
    $display("%s", $typename(unpacked_array));
    $display("%s", $typename(queue));
    $display("%s", $typename(associative_array));
  end
endmodule
