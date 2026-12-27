module top;
  initial begin
    #10 $display("first");
    #10 $display("second");
  end
  initial #15 $display("between");
endmodule
