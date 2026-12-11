class myClass;
  extern task t1;
  extern virtual task t2(int arg);
endclass

// 1800-2017 8.24: out-of-block task declarations
task myClass::t1;
endtask

task myClass::t2(int arg);
endtask

module main;
endmodule
