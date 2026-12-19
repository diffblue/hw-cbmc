// Processes and their control: fork with join_any and join_none (9.3.2),
// disable of a named block from another process and of enclosing blocks
// (9.6.2), do-while, return from a task in a forever loop, named events
// (15.5), event controls with iff and on the edge of a vector (the least
// significant bit, 9.4.2) and with or.
module tb;
  event e1, e2;
  logic clk = 0, en = 0;
  logic [3:0] v = 0;
  int n = 0, m = 0;
  always #5 clk = ~clk;
  task automatic count(input int k, output int r);
    r = 0;
    forever begin
      if (r == k) return;
      r++;
    end
  endtask
  initial begin : main
    int r;
    // join_any: continues when the first branch ends; the others go on
    fork
      #3 $display("%0t a", $time);
      #1 $display("%0t b", $time);
      #2 $display("%0t c", $time);
    join_any
    $display("%0t after join_any", $time);
    #5 $display("%0t later", $time);
    // join_none: the parent goes on at once
    fork
      #4 $display("%0t e", $time);
      begin #1 $display("%0t d", $time); end
    join_none
    $display("%0t after join_none", $time);
    #5 $display("%0t later", $time);
    // disable of a named block from another process (9.6.2)
    fork
      begin : worker
        repeat (10) begin #1 n++; end
        $display("not printed");
      end
      #4.5 disable worker;
    join
    $display("%0t n=%0d", $time, n);
    // disable of an enclosing named block works like break and continue
    n = 0;
    begin : outer
      for (int i = 0; i < 10; i++) begin : body
        if (i == 2) disable body;
        if (i == 5) disable outer;
        n += i;
      end
    end
    $display("n=%0d", n);
    n = 0;
    do n += 3; while (n < 10);
    $display("n=%0d", n);
    count(4, r);
    $display("r=%0d", r);
    // events
    fork
      begin @e1 $display("%0t e1", $time); -> e2; end
      begin @(e2) $display("%0t e2", $time); end
      #1 -> e1;
    join
    // event controls with iff and edges of a vector (9.4.2)
    fork
      begin @(posedge clk iff en) $display("%0t clk with en", $time); end
      begin @(posedge v) $display("%0t posedge v=%b", $time, v); end
      begin @(v or n) $display("%0t v or n", $time); end
      begin #12 v = 4'b0010; #10 v = 4'b0011; en = 1; end
    join
    $finish;
  end
endmodule
