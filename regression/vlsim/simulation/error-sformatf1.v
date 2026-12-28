module top;
  integer q = 15;
  initial
    $error("%s, %0d", $sformatf("q=%0d", q), q);
endmodule
