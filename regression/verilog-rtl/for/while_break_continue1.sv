// break and continue in while and repeat loops, IEEE 1800-2017 12.8.
module main;

  initial begin : blk
    int i, sum, n;
    i = 0;
    sum = 0;
    while(1) begin
      i++;
      if(i == 3)
        continue;
      if(i == 6)
        break;
      sum += i;
    end
    while_i: assert(i == 6);
    while_sum: assert(sum == 1 + 2 + 4 + 5);

    n = 0;
    repeat(10) begin
      n++;
      if(n == 4)
        break;
    end
    repeat_n: assert(n == 4);
  end

endmodule
