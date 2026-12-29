module top;
  // 'logic' is a keyword from 1800-2005 on, and an identifier before
  reg logic;
  initial begin
    logic = 1;
    $display("logic is %b", logic);
  end
endmodule
