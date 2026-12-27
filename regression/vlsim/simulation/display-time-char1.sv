module top;
  reg [7:0] c;
  reg [15:0] w;
  integer t;
  initial begin
    c = 65;
    w = 16'h4142;
    t = 7;
    #5 $display("[%t] [%t] [%s]", $time, t, "x");
    $display("[%c] [%s] [%s]", c, w, 101);
  end
endmodule
