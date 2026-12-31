// The size of a dynamically sized dimension other than the first depends on
// the element, hence such a dimension cannot be queried (20.7.1).
module array_query3;
  int dd [2] [];
  initial begin
    $display("%0d %0d", $dimensions(dd), $size(dd[0]));
    $display("%0d", $size(dd, 2));
  end
endmodule
