module top;
  initial begin
    int i;
    for(i = 0; i < 256; i++)
      if(i > 100)
        break;
    $display("i = %d", i);
  end
endmodule
