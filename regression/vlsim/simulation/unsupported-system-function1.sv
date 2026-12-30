module top;
  integer i;
  initial begin
    $display("before");
    i = $rtoi(3.5);
    $display("after");
  end
endmodule
