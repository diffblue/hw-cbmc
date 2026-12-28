module top;
  integer q = 15;
  initial
    #1 $fatal($sformatf("q is %0d, 100%%d", q), " end");
endmodule
