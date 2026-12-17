// randcase (18.16): only branches with nonzero weight are taken;
// randsequence is not simulated.
module top;
  int a, n;
  initial begin
    n = 0;
    repeat (20) begin
      randcase
        0 : a = 4;
        1 : a = 1;
        2 : a = 2;
      endcase
      if (a == 1 || a == 2) n++;
    end
    $display("%0d", n);
    randcase
      0 : a = 5;
    endcase
    $display("%0d", a);
  end
endmodule
