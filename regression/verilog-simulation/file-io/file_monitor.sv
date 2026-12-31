// $fmonitor and $fstrobe (1800-2017 21.3.2)
module main;
  int fd1, fd2, r;
  logic [3:0] a = 0;
  string line;

  initial begin
    fd1 = $fopen("data_file_monitor1.out", "w");
    fd2 = $fopen("data_file_monitor2.out", "w");
    $fmonitor(fd1, "%0t a=%0d", $time, a);
    $fmonitorb(fd1, a);
    $fmonitorh(fd2, a);
    // does not replace those of files, and $monitoroff does not stop them
    $monitor("monitor %0d", a);
    $monitoroff;
    $fstrobe(fd2, "strobe %0d", a);
    a = 1;
    #1 a = 2;
    #1 $fclose(fd2);
    a = 3;
    #1 $fclose(fd1);
    a = 4;
    #1;
    fd1 = $fopen("data_file_monitor1.out", "r");
    while($fgets(line, fd1) != 0) $write("1> %s", line);
    fd2 = $fopen("data_file_monitor2.out", "r");
    while($fgets(line, fd2) != 0) $write("2> %s", line);
  end
endmodule
