// Only the %m of a format string is replaced (1800-2017 21.2.1): not that
// of an argument of %s, and not after %%.
module main;
  initial begin : b
    $display("1 %s|%m", "%m");
    $display("2 %%m %0m %M");
    $display("3 %d", 8'd5, " %m");
    $display("4 ", "%m");
    begin : \x%d
      $display("5 %m %0d", 7);
    end
  end
endmodule
