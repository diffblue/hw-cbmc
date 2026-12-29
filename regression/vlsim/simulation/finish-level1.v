module top;
  initial begin
    #5 $display("done");
    $finish(1);
    $display("not reached");
  end
endmodule
