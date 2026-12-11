module top;
  reg clk;
  initial begin
    clk = 0;
    forever begin
      #5 clk = ~clk;
      $display("clk = %d", clk);
    end
  end
  initial begin
    #12 $display("finishing");
    $finish;
  end
endmodule
