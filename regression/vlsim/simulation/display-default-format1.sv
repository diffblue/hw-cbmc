module top;
  reg [2:0] n;
  reg [7:0] h;
  reg [5:0] o;
  initial begin
    n = 5; h = 8'h12; o = 6'o27;
    $display("n = ", n, ", h = %h", h, " ", n);
    $display(n, n);
    $displayb(n);
    $displayh(h);
    $displayo(o);
    $displayh("h = ", h);
    $write(n, "\n");
    $writeb(n, "\n");
    $display();
    $display("done");
  end
endmodule
