-- IEEE 1076-2008 3.3.1: "If a simple name appears at the end of an
-- architecture body, it shall repeat the identifier of the architecture
-- body."
entity end_name_architecture is
end;
architecture rtl of end_name_architecture is
begin
end wrong; -- illegal: does not repeat rtl
