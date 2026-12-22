// 15.3, 15.4: semaphore and mailbox (std package classes)
module m;
  mailbox #(string) mb = new;
  mailbox #(int) bounded = new(1);
  semaphore sem = new(1);
  initial begin
    string s;
    fork
      begin mb.get(s); $display("%0t got %s", $time, s); end
      begin #5 mb.put("hello"); end
      begin sem.get(); $display("%0t sem1", $time); #3 sem.put(); end
      begin #1 sem.get(); $display("%0t sem2", $time); end
      begin bounded.put(1); $display("%0t p1", $time); bounded.put(2); $display("%0t p2", $time); end
      begin
        int v;
        #7 bounded.get(v); $display("%0t v=%0d", $time, v);
        #1 void'(bounded.try_get(v)); $display("%0t v=%0d num=%0d", $time, v, bounded.num());
        $display("%0d %0d", bounded.try_get(v), sem.try_get());
      end
    join
  end
endmodule
