module top;
  integer j;
  reg [7:0] r;
  initial begin
    j = -7;
    $display("j = %d", j);
    if(j == -7) $display("equal"); else $display("not equal");
    if(j < 0) $display("negative"); else $display("not negative");
    j = -j;
    $display("-j = %d", j);
    r = 3;
    r = -r;
    $display("r = %d", r);
    j = +5;
    $display("+5 = %d", j);
  end
endmodule
