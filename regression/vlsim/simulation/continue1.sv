module top;
  initial begin
    int sum;
    sum = 0;
    for(int i = 0; i < 10; i++)
    begin
      if(i % 2 == 0)
        continue;
      sum += i;
    end
    $display("sum = %d", sum);
  end
endmodule
