module top;
  task wait_and_print(input integer d);
    begin
      #d;
      $display("task done [%t]", $time);
    end
  endtask

  initial begin
    wait_and_print(5);
    wait_and_print(7);
    $display("main done [%t]", $time);
  end

  initial begin
    #6 $display("other [%t]", $time);
  end
endmodule
