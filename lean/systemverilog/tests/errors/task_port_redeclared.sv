// a port declared in the port list of a task cannot be declared again in
// its body (23.9)
module m;
  task t(input int b);
    int b;
  endtask
endmodule
