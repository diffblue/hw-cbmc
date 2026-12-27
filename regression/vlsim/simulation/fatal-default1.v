module top;
  initial begin
    #2 $fatal("message only");
  end
endmodule
