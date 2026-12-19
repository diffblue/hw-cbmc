// randsequence is not simulated: svsim reports an unsupported construct.
module top;
  int x;
  initial begin
    randsequence(main)
      main : { x = 1; };
    endsequence
    $display("%0d", x);
  end
endmodule
