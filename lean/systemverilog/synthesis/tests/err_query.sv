// An array query function (20.7) with a dimension that is not a constant
// is reported, not computed for dimension 1.
module err_query(input logic [1:0] k, output int n);
  logic [3:0] p [0:1][0:2];
  assign n = $size(p, k);
endmodule
